/-
Tests of `Knot.IntFramedLink.IsFramedBy`.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Kirby.TwoHandlebody
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# Tests of tubes of framed links

Every framed link has such a tube, a tube frames one framed link only, the twisted tubes of the
unknot and of the Hopf link have the framings that they should, and the notion agrees with
zero-framed tubes, with framings counted by meridians and with 2-handlebodies.
-/

namespace Knot.IntFramedLink

open scoped Manifold ContDiff
open Metric

variable {n : ℕ}

/-- Property: every framed link of the 3-sphere is framed by some tube. -/
theorem exists_isFramedBy
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ T, L.IsFramedBy T :=
  (Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing).imp
    fun _ h => h.2

/-- Example and non-example: the tube of the great circle twisted `k` times frames the `m`-framed
unknot just when `m = k`, so signs count. -/
theorem isFramedBy_tube_iff (k m : ℤ) :
    IsFramedBy ⟨SphereTube.greatCircle, fun _ => m⟩ (SphereTube.tube k) ↔ m = k := by
  simp [IsFramedBy, SphereTube.sphereLinkingNumber_corePair_tube, eq_comm]

/-- Property: reflecting the discs of a tube, which changes whether it keeps the orientation of
the sphere, keeps the parallels and so the framings. -/
theorem isFramedBy_conj_iff
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube L.toLink) :
    L.IsFramedBy T.conj ↔ L.IsFramedBy T := by
  have h (i : Fin n) : T.conj.corePair i = T.corePair i := by
    refine Link.ext fun j t => ?_
    show T i (t, (starRingEnd ℂ) (j : ℕ)) = T i (t, (j : ℕ))
    rw [Complex.conj_natCast]
  simp [IsFramedBy, h]

/-- Non-example: the tube twisted once does not frame the unknot with framing `-1`. -/
theorem not_isFramedBy_tube_one :
    ¬ IsFramedBy ⟨SphereTube.greatCircle, fun _ => -1⟩ (SphereTube.tube 1) := by
  simp [isFramedBy_tube_iff]

/-- Example: the Hopf tube twisted `k` times on the first component frames the framings
`(a, b)` just when they are `(k, 0)`, so every component counts. -/
theorem isFramedBy_hopfTube_iff (k a b : ℤ) :
    IsFramedBy ⟨Kirby.complexHopf, ![a, b]⟩ (Kirby.hopfTube k) ↔ a = k ∧ b = 0 := by
  simp [IsFramedBy, Kirby.sphereLinkingNumber_corePair_hopfTube, Fin.forall_fin_two, eq_comm]

/-- Property: a tube frames at most one framed link on its link. -/
theorem IsFramedBy.eq {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {f f' : Fin n → ℤ} {T : Tube L} (h : IsFramedBy ⟨L, f⟩ T) (h' : IsFramedBy ⟨L, f'⟩ T) :
    f = f' :=
  funext fun i => (h i).symm.trans (h' i)

/-- Property: the tubes of the link with all framings `0` are the zero-framed ones. -/
theorem isFramedBy_zero_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Tube L) : IsFramedBy ⟨L, fun _ => 0⟩ T ↔ T.IsZeroFramed :=
  (Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).symm

/-- Property: for a tube that keeps the orientation of the sphere the parallel is homologous to
the framing times the meridian. -/
theorem isFramedBy_iff_hasFraming
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube L.toLink)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    L.IsFramedBy T ↔ ∀ i, T.HasFraming i (L.framing i) :=
  forall_congr' fun i => (Tube.hasFraming_iff_sphereLinkingNumber_corePair T hT i _).symm

/-- Property: the handles of the 2-handlebody of a framed link are attached along its tubes. -/
theorem isTwoHandlebody_iff_exists_isFramedBy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W) :
    Kirby.IsTwoHandlebody L W o ↔ IsManifold I ∞ W ∧ ∃ T, L.IsFramedBy T ∧
      ∃ φ g η, Kirby.IsTwoHandlebodyData o T φ g η :=
  Iff.rfl

end Knot.IntFramedLink
