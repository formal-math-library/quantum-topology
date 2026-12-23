/-
Twists of the one-holed torus which are not twist moves of its standard marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Action
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Seams
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Stabiliser
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Turns
import Canon.Lemmas.Surface.Primitive
import Canon.Surface.LegoGraph

/-!
# Twists which are not twist moves

On the one-holed torus the twist about the closed seam, which crosses the curve of the standard
marking, gives the curve a turn along the first circle, which no twist move does.  Turning twice
about the curve of the standard marking is no twist move either: carried by the quarter turn, the
seam makes two turns, while a twist about a curve parallel to the boundary makes none and a twist
about the curve one.

* `Surface.TwistNotWitness.not_isTwistMove_seam`, `not_isTwistMove_twice`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface.TwistNotWitness

open BordismPresentation BordismPresentation.OneHoledTorus Set

/-- The curves about which a twist move of the standard marking twists do not turn along the first
circle. -/
theorem turns_eq_zero {c : Set Body}
    (hc : c ∈ marking.curves ∨ ∃ d, IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus c d)
    {δ : C(Circle, Body)} (hδ : range δ ⊆ c) : turns δ = 0 := by
  rcases hc with rfl | ⟨d, hd, hcd⟩
  · show Circle.degree _ = 0
    rw [show firstCoord.comp δ = ContinuousMap.const Circle negOne from
      ContinuousMap.ext fun z => Subtype.ext (hδ (mem_range_self z)), Circle.degree_const]
  · exact turns_eq_zero_of_coboundAnnulus hd hcd hδ

/-- The twist about the closed seam is no twist move of the standard marking. -/
theorem not_isTwistMove_seam {t : homeoGroup eSurface.orientation (∅ : Set Body)}
    {M' : Marking eSurface}
    (ht : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk t))
    (hi : Marking.IsImage (t : Body ≃ₜ Body) marking M') : ¬ marking.IsTwistMove M' := by
  rintro ⟨c, h, hc, hh, hhi⟩
  set γ : C(Circle, Body) := ⟨curveLoop, isEmbedding_curveLoop.continuous⟩
  set δ : C(Circle, Body) := ((h : Body ≃ₜ Body).symm : C(Body, Body)).comp
    (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) with hδ
  have hsub : range δ ⊆ curve := by
    have e : (h : Body ≃ₜ Body) '' curve = (t : Body ≃ₜ Body) '' curve := by
      have := hhi.1.symm.trans hi.1
      simpa [show marking.curves = {curve} from rfl] using this
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy, hye⟩ := e.symm.subset (mem_image_of_mem (t : Body ≃ₜ Body)
      (range_curveLoop ▸ mem_range_self z : curveLoop z ∈ curve))
    show (h : Body ≃ₜ Body).symm ((t : Body ≃ₜ Body) (curveLoop z)) ∈ curve
    rwa [← hye, Homeomorph.symm_apply_apply]
  have e : ((h : Body ≃ₜ Body) : C(Body, Body)).comp δ =
      ((t : Body ≃ₜ Body) : C(Body, Body)).comp γ :=
    ContinuousMap.ext fun z => (h : Body ≃ₜ Body).apply_symm_apply _
  have h0 := turns_twist hh (Or.inl fun _ => turns_eq_zero hc) δ
  rw [e, turns_eq, torusClass_twist_seam ht, torusClass_curveLoop,
    turns_eq_zero (c := curve) (Or.inl rfl) hsub] at h0
  norm_num at h0

/-- Twice the twist about the curve is no twist move of the standard marking. -/
theorem not_isTwistMove_twice {t : homeoGroup eSurface.orientation (∅ : Set Body)}
    {M' : Marking eSurface}
    (ht : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t))
    (hi : Marking.IsImage ((t * t : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)
      marking M') : ¬ marking.IsTwistMove M' := by
  rintro ⟨c, h, hc, hh, hhi⟩
  set k : homeoGroup eSurface.orientation (∅ : Set Body) := (t * t)⁻¹ * h with hk
  have hk' : Marking.IsImage (X := eSurface) (k : Body ≃ₜ Body) marking marking := by
    simpa [hk] using hhi.trans hi.symm
  set γ : C(Circle, Body) := ⟨seamLoop, isEmbedding_seamLoop.continuous⟩
  set δ := ((k : Body ≃ₜ Body) : C(Body, Body)).comp γ
  have e : ((h : Body ≃ₜ Body) : C(Body, Body)).comp γ = ((t : Body ≃ₜ Body) : C(Body, Body)).comp
      (((t : Body ≃ₜ Body) : C(Body, Body)).comp δ) := by
    refine ContinuousMap.ext fun z => ?_
    simp [δ, hk]
  have hclass : torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) = ![1, 2] := by
    rw [e, torusClass_twist_curve ht, torusClass_twist_curve ht,
      torusClass_seamLoop_of_isImage hk']
    simp
  rcases hc with hc | ⟨d, hd, hcd⟩
  · obtain rfl : c = curve := hc
    rw [torusClass_twist_curve hh, torusClass_seamLoop] at hclass
    simpa using congrFun hclass 1
  -- read after the quarter turn, the second coordinate is the turns
  obtain ⟨tc, tb, -, -, hq⟩ := exists_leftTwists
  set g : homeoGroup eSurface.orientation (∅ : Set Body) := tc * tb * tc
  have hcs : IsLeftDehnTwist eSurface.orientation ((g : Body ≃ₜ Body) '' c)
      (HomeoMod.mk (g * h * g⁻¹)) := by
    obtain ⟨u, f, f', c₀, he, hf, hc₀, htc⟩ := hh
    refine ⟨g * u, f, f', c₀, he, hf, by rw [← hc₀, image_image]; rfl, ?_⟩
    simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev] at htc ⊢
    rw [← htc]
    group
  have hd' : CoboundAnnulus ((g : Body ≃ₜ Body) '' c) d := by
    have h1 := CoboundAnnulus.image hcd (e := (g : Body ≃ₜ Body)) (g : Body ≃ₜ Body).isEmbedding
    rwa [BordismPresentation.image_eq_of_subset_boundary (X := eSurface) g
      (BordismPresentation.subset_boundary_of_isBoundaryCircle hd)] at h1
  have h0 := turns_twist hcs (Or.inl fun _ => turns_eq_zero_of_coboundAnnulus hd hd')
    (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ)
  have e' : (((g * h * g⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ((g : Body ≃ₜ Body) : C(Body, Body)).comp (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) :=
    ContinuousMap.ext fun z => by simp
  rw [e', turns_eq, turns_eq, hq, hq, hclass, torusClass_seamLoop] at h0
  norm_num at h0

end Surface.TwistNotWitness
