import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonConnected

/-!
# The smooth points of two lines that meet in two points
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  MvPolynomial

noncomputable section

namespace ComplementaryLemmas.TwoGon

variable {K : Type u} [CommRing K] {m : ℕ} {T : Over (Spec (.of K))}

/-- A point of the affine line is given by its coordinate. -/
theorem linePoint_appTop (f : T ⟶ line K) : linePoint (f.left.appTop (lineCoord K)) = f :=
  Over.OverMorphism.ext (AffineSpace.hom_ext
    ((AffineSpace.homOfVector_over _ _).trans (Over.w f).symm)
    fun _ => AffineSpace.homOfVector_appTop_coord _ _ _)

variable (K) in
theorem smoothOfRelativeDimension_line : SmoothOfRelativeDimension 1 (line K).hom := by
  have := AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  rwa [Nat.card_unique] at this

variable (K) in
/-- The multiplicative group as an open part of the line. -/
def torusToLine : torus K ⟶ line K := 
  linePoint (unitOf (𝟙 (torus K)) : Γ((torus K).left, ⊤))

theorem appTop_comp_torusToLine (f : T ⟶ torus K) :
    (f ≫ torusToLine K).left.appTop (lineCoord K) = unitOf f := by
  have h : (torusToLine K).left.appTop (lineCoord K) = unitOf (𝟙 (torus K)) := appTop_linePoint _
  have h' := congrArg Units.val (unitOf_comp f (𝟙 (torus K)))
  rw [Category.comp_id] at h'
  refine Eq.trans ?_ h'.symm
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  exact congrArg f.left.appTop h

instance : IsOpenImmersion (torusToLine K).left := by
  refine (isOpenImmersion_of_isUnit (torusToLine K) (lineCoord K) ?_ fun T f hf => ?_).1
  · rw [← Category.id_comp (torusToLine K), appTop_comp_torusToLine]
    exact Units.isUnit _
  · obtain ⟨t, ht⟩ := hf
    refine ⟨unitPoint t, ?_, fun g hg => ?_⟩
    · change _ ≫ _ = _
      rw [← linePoint_appTop f, ← linePoint_appTop (_ ≫ _), appTop_comp_torusToLine,
        unitOf_unitPoint, ht]
    · change g ≫ _ = _ at hg
      rw [← unitPoint_unitOf g]
      congr 1
      exact Units.ext (by rw [ht, ← hg, appTop_comp_torusToLine])

instance : SmoothOfRelativeDimension 1 (UnitIdempotent.scheme K).hom := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_openCover (isOverCover_component K).openCover fun i => ?_
  change SmoothOfRelativeDimension 1 ((component K i).left ≫ (UnitIdempotent.scheme K).hom)
  rw [Over.w, ← Over.w (torusToLine K)]
  have := smoothOfRelativeDimension_line K
  exact IsZariskiLocalAtSource.comp this _

end ComplementaryLemmas.TwoGon
