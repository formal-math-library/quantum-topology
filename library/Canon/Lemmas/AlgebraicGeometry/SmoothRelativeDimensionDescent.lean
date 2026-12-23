/-
The relative dimension of a smooth morphism descends along fppf maps.
-/
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Descent of the relative dimension of a smooth morphism

A morphism whose base change along a surjective, flat map locally of finite presentation is smooth
of relative dimension `r` is smooth of relative dimension `r`.

## Main results

* `AlgebraicGeometry.SmoothOfRelativeDimension.of_isPullback_of_surjective`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.SmoothOfRelativeDimension

variable {X Y : Scheme.{u}}

/-- A morphism that is standard smooth of relative dimension `n` on affine opens restricts to one
that is smooth of relative dimension `n`. -/
theorem ι_comp_of_appLE (f : X ⟶ Y) {n : ℕ} {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (hf : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, CommRingCat.hom_comp, CommRingCat.hom_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      U.topIso.commRingCatIsoToRingEquiv
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _
        V.topIso.symm.commRingCatIsoToRingEquiv hf)
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (n + 0) (f.resLE U V e ≫ U.ι))

set_option backward.isDefEq.respectTransparency.types false in
/-- The relative dimension descends along surjective, flat maps locally of finite presentation. -/
theorem of_isPullback_of_surjective {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g) [Surjective g] [Flat g]
    [LocallyOfFinitePresentation g] {r : ℕ} (hf : SmoothOfRelativeDimension r f') :
    SmoothOfRelativeDimension r f := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u})
  have : Smooth f := MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq.flip ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
    (SmoothOfRelativeDimension.smooth r f')
  constructor
  intro x
  obtain ⟨U, hU, V, hV, hx, e, hsm⟩ := Smooth.exists_isStandardSmooth f x
  let := (f.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ :=
    (hsm : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V)).out
  have hn : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
    P.isStandardSmoothOfRelativeDimension rfl
  refine ⟨U, hU, V, hV, hx, e, ?_⟩
  suffices P.dimension = r by rwa [this] at hn
  -- compare on the base change of the chart
  have hc : IsPullback (pullback.snd g' V.ι) (pullback.fst g' V.ι ≫ f') (V.ι ≫ f) g :=
    (IsPullback.of_hasPullback g' V.ι).flip.paste_vert sq
  have hb : SmoothOfRelativeDimension P.dimension (pullback.fst g' V.ι ≫ f') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hc
      (ι_comp_of_appLE f hU hV e hn)
  have hr : SmoothOfRelativeDimension (0 + r) (pullback.fst g' V.ι ≫ f') :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + r) (pullback.fst g' V.ι ≫ f'))
  have : Surjective g' := MorphismProperty.of_isPullback sq.flip ‹Surjective g›
  obtain ⟨x', -⟩ := (pullback.snd g' V.ι).surjective ⟨x, hx⟩
  have : Nonempty (pullback g' V.ι : Scheme) := ⟨x'⟩
  exact (SmoothOfRelativeDimension.unique _ hb hr).trans (zero_add r)

end AlgebraicGeometry.SmoothOfRelativeDimension
