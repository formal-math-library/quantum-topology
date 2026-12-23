/-
Circles and new spheres past a sphere moved behind the first component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Spheres
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereTrack
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces

/-!
# Circles past a sphere moved behind the first component

A birth followed by a diffeomorphism which moves the component behind the new sphere to the front
carries a circle of the first component to the same circle of the first component.  If that
component is a sphere, the birth and the composite bear different points.

## Main results

* `BordismPresentation.StandardPiece.carried_front`: the circles.
* `BordismPresentation.StandardPiece.exists_genusFront`, `exists_joinFront`: the two standard
  belts as circles of the first component.
* `BordismPresentation.StandardPiece.not_isBorn_front`: the born points.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)

/-- The other components are embedded beside a new sphere. -/
theorem injective_keep (hs : List ℕ) : Injective (keep hA hs) := fun z z' h => by
  have h' := (surfaceEquiv (closedValue (builtModel hA) (0 :: hs))).injective h
  exact (surfaceEquiv (closedValue (builtModel hA) hs)).symm.injective
    ((isGluing_glueL_glueR _ _).injective_right h')

/-- **Circles of the first component past a new sphere moved behind it.** -/
theorem carried_front {c : ℕ} {hs : List ℕ}
    (σ : (standardSurface (builtModel hA) (0 :: c :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hA) (c :: 0 :: hs)).carrier)
    (hσ : (standardSurface (builtModel hA) (0 :: c :: hs)).orientation.Preserves
      (standardSurface (builtModel hA) (c :: 0 :: hs)).orientation σ)
    (hfront : ∀ v, σ (surfaceEquiv (closedValue (builtModel hA) (0 :: c :: hs))
        (glueR (componentValue (builtModel hA) 0) (closedValue (builtModel hA) (c :: hs))
          (glueL (componentValue (builtModel hA) c) (closedValue (builtModel hA) hs) v))) =
      surfaceEquiv (closedValue (builtModel hA) (c :: 0 :: hs))
        (glueL (componentValue (builtModel hA) c) (closedValue (builtModel hA) (0 :: hs)) v))
    {C : Set (componentValue (builtModel hA) c).carrier}
    {γ : C(Circle, (standardSurface (builtModel hA) (c :: hs)).carrier)}
    {γ' : C(Circle, (standardSurface (builtModel hA) (c :: 0 :: hs)).carrier)}
    (hγ : ∃ δ : C(Circle, (standardSurface (builtModel hA) (c :: hs)).carrier), IsEmbedding δ ∧
      SameCircle γ δ ∧ range δ = surfaceEquiv _ ''
      (glueL (componentValue (builtModel hA) c) (closedValue (builtModel hA) hs) '' C))
    (hγ' : ∃ δ : C(Circle, (standardSurface (builtModel hA) (c :: 0 :: hs)).carrier),
      IsEmbedding δ ∧ SameCircle γ' δ ∧ range δ = surfaceEquiv _ ''
      (glueL (componentValue (builtModel hA) c) (closedValue (builtModel hA) (0 :: hs)) '' C)) :
    Carried (Cell.cls (builtModel hA) (.birth (c :: hs)) ≫ Hom.ofDiffeo σ hσ) (some γ)
      (some γ') := by
  obtain ⟨δ, hδ, hγδ, hr⟩ := hγ
  obtain ⟨δ', hδ', hγδ', hr'⟩ := hγ'
  let F : C((standardSurface (builtModel hA) (c :: hs)).carrier,
      (standardSurface (builtModel hA) (c :: 0 :: hs)).carrier) :=
    (σ.toHomeomorph : C(_, _)).comp (keep hA (c :: hs))
  have hF : ∀ v, F (surfaceEquiv _ (glueL (componentValue (builtModel hA) c)
      (closedValue (builtModel hA) hs) v)) = surfaceEquiv _
        (glueL (componentValue (builtModel hA) c) (closedValue (builtModel hA) (0 :: hs)) v) :=
    fun v => (congrArg σ (keep_surfaceEquiv hA (c :: hs) _)).trans (hfront v)
  have hFδ : IsEmbedding (F.comp δ) :=
    ((F.comp δ).continuous.isClosedEmbedding
      ((σ.injective.comp (injective_keep hA (c :: hs))).comp hδ.injective)).isEmbedding
  have hFr : range (F.comp δ) = range δ' := by
    rw [ContinuousMap.coe_comp, range_comp, hr, hr']
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (hF v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hF v⟩
  have h := Carried.translate (carried_birth hA (c :: hs) γ)
    (f := Diffeomorph.refl (𝓡 2) (standardSurface (builtModel hA) (c :: hs)).carrier ∞)
    (hf := preserves_refl _) (g := σ) (hg := hσ)
    (x' := Cell.cls (builtModel hA) (.birth (c :: hs)) ≫ Hom.ofDiffeo σ hσ)
    (ofDiffeo_refl_comp _).symm
  refine Carried.congr h (.refl γ) ?_
  exact ((hγδ.map F).trans (sameCircle_of_range_eq hFδ hδ' hFr)).trans hγδ'.symm

variable {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)

/-- The standard belt of a handle inserted, as a circle of the first component. -/
theorem exists_genusFront (a : ℕ) (hs : List ℕ) :
    ∃ δ : C(Circle, (standardSurface (builtModel hA) ((a + 1) :: hs)).carrier),
      IsEmbedding δ ∧ SameCircle (genusBelt hI hA hι a hs) δ ∧ range δ = surfaceEquiv _ ''
      (glueL (componentValue (builtModel hA) (a + 1)) (closedValue (builtModel hA) hs) ''
        componentLongitude ι (a + 1) 0) :=
  let ⟨_, _, _, _, _, he, _, hr⟩ := genusBelt_spec hI hA hι a hs
  ⟨_, he, .refl _, hr⟩

/-- The standard belt of a join, as a circle of the first component. -/
theorem exists_joinFront (a b : ℕ) (hs : List ℕ) :
    ∃ δ : C(Circle, (standardSurface (builtModel hA) ((b + a) :: hs)).carrier),
      IsEmbedding δ ∧ SameCircle (joinBelt hI hA a b hs) δ ∧ range δ = surfaceEquiv _ ''
      (glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs) ''
        componentNeck J a b) := by
  obtain ⟨_, _, _, _, _, he, _, _, k, hk, h0, h', h1⟩ := joinBelt_spec hI hA a b hs
  let δ := ((k 1 : (standardSurface (builtModel hA) ((b + a) :: hs)).carrier ≃ₜ _) :
    C((standardSurface (builtModel hA) ((b + a) :: hs)).carrier,
      (standardSurface (builtModel hA) ((b + a) :: hs)).carrier)).comp (joinBelt hI hA a b hs)
  have hδ : IsEmbedding δ := (k 1).isEmbedding.comp he
  have hr : range δ = k 1 '' range (joinBelt hI hA a b hs) := range_comp (k 1) _
  exact ⟨δ, hδ, CrossingPair.sameCircle_of_isotopic he hδ ⟨k, hk, h0, h', hr.symm⟩, hr.trans h1⟩

/-- What a standard birth bears lies in the new sphere. -/
theorem exists_glueL_of_isBorn {hs : List ℕ} {v}
    (hv : IsBorn (Cell.cls (builtModel hA) (.birth hs)) v) :
    ∃ w, surfaceEquiv (closedValue (builtModel hA) (0 :: hs))
      (glueL (componentValue (builtModel hA) 0) (closedValue (builtModel hA) hs) w) = v := by
  obtain ⟨z, rfl⟩ := (surfaceEquiv (closedValue (builtModel hA) (0 :: hs))).surjective v
  rcases glue_cases (componentValue (builtModel hA) 0) (closedValue (builtModel hA) hs) z with
    ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨w, rfl⟩
  · refine absurd hv (Linked.not_isBorn (z := surfaceEquiv _ w) ?_)
    have h := (carried_birth hA hs
      (ContinuousMap.const Circle (surfaceEquiv (closedValue (builtModel hA) hs) w))).linked
    exact (congrArg (Linked _ _) (keep_surfaceEquiv hA hs w)).mp h

/-- **A sphere moved behind the new one bears different points.** -/
theorem not_isBorn_front {hs : List ℕ}
    (σ : (standardSurface (builtModel hA) (0 :: 0 :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hA) (0 :: 0 :: hs)).carrier)
    (hσ : (standardSurface (builtModel hA) (0 :: 0 :: hs)).orientation.Preserves
      (standardSurface (builtModel hA) (0 :: 0 :: hs)).orientation σ)
    (hfront : ∀ v, σ (surfaceEquiv (closedValue (builtModel hA) (0 :: 0 :: hs))
        (glueR (componentValue (builtModel hA) 0) (closedValue (builtModel hA) (0 :: hs))
          (glueL (componentValue (builtModel hA) 0) (closedValue (builtModel hA) hs) v))) =
      surfaceEquiv (closedValue (builtModel hA) (0 :: 0 :: hs))
        (glueL (componentValue (builtModel hA) 0) (closedValue (builtModel hA) (0 :: hs)) v))
    {v} (hv : IsBorn (Cell.cls (builtModel hA) (.birth (0 :: hs))) v) :
    ¬IsBorn (Cell.cls (builtModel hA) (.birth (0 :: hs)) ≫ Hom.ofDiffeo σ hσ) v := fun h => by
  obtain ⟨w, rfl⟩ := exists_glueL_of_isBorn hA hv
  rw [← hfront w] at h
  have h' := (isBorn_iff_of_comm (x := Cell.cls (builtModel hA) (.birth (0 :: hs)))
    (f := Diffeomorph.refl (𝓡 2) (standardSurface (builtModel hA) (0 :: hs)).carrier ∞)
    (hf := preserves_refl _) (g := σ) (hg := hσ) (ofDiffeo_refl_comp _).symm _).1 h
  obtain ⟨w', hw'⟩ := exists_glueL_of_isBorn hA h'
  exact glueL_ne_glueR _ _ _ _ ((surfaceEquiv _).injective hw')

end BordismPresentation.StandardPiece
