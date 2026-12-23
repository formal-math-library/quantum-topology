/-
Twist moves on the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.LegoTests.TwistNot
import Canon.FurtherNotions.SeamMoves
import Canon.FurtherNotions.SeamMoves.Witnesses.Torus

/-!
# Twist moves on the torus with one hole

The marking of the torus with one hole has a cut of class `(0, 1)`, which a loop of class `(1, 0)`
crosses once.  A twist move from it either changes no class in the torus or adds to each class
`(a, b)` the multiple `(0, a)` of the cut.

## Main result

* `FurtherNotions.SeamMoves.torusClass_of_isDehnTwistMove`
-/

open scoped Manifold ContDiff
open Set Surface FurtherTheory BordismPresentation BordismPresentation.OneHoledTorus

noncomputable section

namespace FurtherNotions.SeamMoves

/-- A twist about a curve parallel to the boundary changes no class in the torus. -/
theorem torusClass_of_coboundAnnulus {c d : Set Body} (hd : IsBoundaryCircle (𝓡∂ 2) d)
    (hcd : CoboundAnnulus c d) {h : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    (hh : IsLeftDehnTwist OneHoledTorus.eSurface.orientation c (HomeoMod.mk h))
    (γ : C(Circle, Body)) :
    torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) = torusClass γ := by
  -- read after the quarter turn, the second coordinate is the turns
  obtain ⟨tc, tb, -, -, hq⟩ := exists_leftTwists
  set g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body) := tc * tb * tc
  have hcs := BordismPresentation.Markings.isLeftDehnTwist_conj (X := OneHoledTorus.eSurface) g hh
  have hd' : CoboundAnnulus ((g : Body ≃ₜ Body) '' c) d := by
    have h1 := CoboundAnnulus.image hcd (e := (g : Body ≃ₜ Body)) (g : Body ≃ₜ Body).isEmbedding
    rwa [BordismPresentation.image_eq_of_subset_boundary (X := OneHoledTorus.eSurface) g
      (BordismPresentation.subset_boundary_of_isBoundaryCircle hd)] at h1
  have h0 := turns_twist hh (Or.inl fun _ => turns_eq_zero_of_coboundAnnulus hd hcd) γ
  have h1 := turns_twist hcs (Or.inl fun _ => turns_eq_zero_of_coboundAnnulus hd hd')
    (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ)
  have e : (((g * h * g⁻¹ : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
      Body ≃ₜ Body) : C(Body, Body)).comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ((g : Body ≃ₜ Body) : C(Body, Body)).comp (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) :=
    ContinuousMap.ext fun z => by simp
  rw [e, turns_eq, turns_eq, hq, hq] at h1
  ext i
  fin_cases i
  · exact h0
  · simpa using h1

/-- **The hand of the twist move.**  Every homeomorphism which gives a twist move of the marking
keeps all classes, or it turns the class `(a, b)` to `(a, a + b)`. -/
theorem torusClass_of_isDehnTwistMove
    {M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle}
    (h : IsDehnTwistMove torusMarking M)
    {g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    (hg : Marking.IsImage (g : Body ≃ₜ Body) torusMarking M) :
    (∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass γ) ∨
    ∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0, torusClass γ 0 + torusClass γ 1] := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  have key := fun γ => torusClass_eq_of_isImage
    ((Marking.isImage_iff_of_seams (isOfSeams_ofStandard _ _) (isOfSeams_image hg)).1 hg)
    ((Marking.isImage_iff_of_seams (isOfSeams_ofStandard _ _) (isOfSeams_image hg)).1 hi) γ
  rcases hc with hc | ⟨d, hd, hcd⟩
  · obtain rfl : c = curve := hc
    exact .inr fun γ => (key γ).trans (torusClass_twist_curve ht γ)
  · exact .inl fun γ => (key γ).trans (torusClass_of_coboundAnnulus hd hcd ht γ)

/-- Some twist move turns `(a, b)` to `(a, a + b)`. -/
theorem exists_isDehnTwistMove_torus :
    ∃ (M : FurtherTheory.Marking OneHoledTorus.eSurface IsStraightTriangle)
      (g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)),
      IsDehnTwistMove torusMarking M ∧ Marking.IsImage (g : Body ≃ₜ Body) torusMarking M ∧
        ∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
          ![torusClass γ 0, torusClass γ 0 + torusClass γ 1] := by
  obtain ⟨t, -, ht, -⟩ := exists_leftTwists
  obtain ⟨M, hM⟩ := Marking.exists_isImage (X := OneHoledTorus.eSurface) t torusMarking
  exact ⟨M, t, ⟨curve, t, .inl rfl, ht, hM⟩, hM, torusClass_twist_curve ht⟩

/-- The powers of a left-handed twist about the cut. -/
theorem torusClass_twist_zpow {t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist OneHoledTorus.eSurface.orientation curve (HomeoMod.mk t)) (n : ℤ)
    (γ : C(Circle, Body)) :
    torusClass ((((t ^ n : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
      Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0, n * torusClass γ 0 + torusClass γ 1] := by
  have hmul : ∀ (g h : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body))
      (γ : C(Circle, Body)), (((g * h : homeoGroup OneHoledTorus.eSurface.orientation
        (∅ : Set Body)) : Body ≃ₜ Body) : C(Body, Body)).comp γ =
      ((g : Body ≃ₜ Body) : C(Body, Body)).comp (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) :=
    fun _ _ _ => rfl
  induction n generalizing γ with
  | zero =>
    ext i
    fin_cases i <;> simp
    all_goals rfl
  | succ n ih =>
    rw [zpow_add_one, hmul, ih, torusClass_twist_curve ht]
    ext i
    fin_cases i <;> simp
    ring
  | pred n ih =>
    rw [zpow_sub_one, hmul, ih]
    set δ := (((t⁻¹ : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
      Body ≃ₜ Body) : C(Body, Body)).comp γ
    have h := torusClass_twist_curve ht δ
    rw [← hmul, mul_inv_cancel] at h
    rw [show torusClass γ = _ from h]
    ext i
    fin_cases i <;> simp
    ring

end FurtherNotions.SeamMoves
