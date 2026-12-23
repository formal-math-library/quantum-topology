/-
The boundary torus of a knotted tube.
-/
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.Genus.Isotopic
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# The boundary torus of a knotted tube

A loop is the same as a map of the circle, so by the loop theorem the boundary torus of a tube
about a knot that is not an unknot is injective on fundamental groups in the exterior.

## Main results

* `Canon.nullhomotopic_of_circle_loop`: a circle map whose loop is null-homotopic is.
* `Canon.Knot.isPi1Injective_boundaryTorus`.
-/

noncomputable section

open Set Topology
open scoped unitInterval Real

namespace Canon

/-- The circle run through once. -/
private def circleParam : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩

private theorem surjective_circleParam : Function.Surjective circleParam := fun z => by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine ⟨⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  refine Circle.exp_eq_exp.2 ⟨-⌊x / (2 * π)⌋, ?_⟩
  show 2 * π * Int.fract (x / (2 * π)) = x + _
  rw [Int.fract]
  push_cast
  field_simp
  ring

private theorem eq_of_circleParam_eq {s t : I} (h : circleParam s = circleParam t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hst : (s : ℝ) = t + m := by
    have := Real.pi_pos
    field_simp at hm
    linarith
  have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [s.2.1, t.2.2])
  have h2 : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [s.2.2, t.2.1])
  interval_cases m
  · push_cast at hst
    exact .inr (.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
  · exact .inl (Subtype.ext (by simpa using hst))
  · push_cast at hst
    exact .inr (.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)

/-- A loop is a map of the circle. -/
theorem exists_circle_map_of_loop {X : Type*} [TopologicalSpace X] {a : X} (l : Path a a) :
    ∃ γ : C(Circle, X), ∀ t : I, γ (Circle.exp (2 * π * t)) = l t := by
  have hq : IsQuotientMap circleParam :=
    circleParam.continuous.isClosedMap.isQuotientMap circleParam.continuous surjective_circleParam
  have hcomp : Function.FactorsThrough (l : C(I, X)) circleParam := fun s t h => by
    rcases eq_of_circleParam_eq h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨hq.lift (f := circleParam) _ hcomp, fun t =>
    DFunLike.congr_fun (hq.lift_comp _ hcomp) t⟩

/-- A map of the circle whose loop is null-homotopic is null-homotopic. -/
theorem nullhomotopic_of_circle_loop {X : Type*} [TopologicalSpace X] {a : X} {l : Path a a}
    (hl : l.Homotopic (Path.refl a)) {γ : C(Circle, X)}
    (hγ : ∀ t : I, γ (Circle.exp (2 * π * t)) = l t) : γ.Nullhomotopic := by
  obtain ⟨H⟩ := hl
  let q : C(I × I, I × Circle) := (ContinuousMap.id I).prodMap circleParam
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    (Function.surjective_id.prodMap surjective_circleParam)
  have hcomp : Function.FactorsThrough (H.toHomotopy.toContinuousMap) q := by
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
    rcases eq_of_circleParam_eq h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (H.eq_snd u (.inl rfl)).trans (H.eq_snd u (.inr rfl)).symm
    · exact (H.eq_snd u (.inr rfl)).trans (H.eq_snd u (.inl rfl)).symm
  let G := hq.lift (f := q) _ hcomp
  have hG : ∀ u s, G (u, circleParam s) = H (u, s) := fun u s =>
    DFunLike.congr_fun (hq.lift_comp _ hcomp) (u, s)
  refine ⟨a, ⟨{ toContinuousMap := G, map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩⟩
  all_goals obtain ⟨s, rfl⟩ := surjective_circleParam z
  · exact ((hG 0 s).trans (H.apply_zero s)).trans (hγ s).symm
  · exact (hG 1 s).trans (H.apply_one s)

/-- The boundary torus of a tube about a knot that is not an unknot is injective on fundamental
groups in the exterior. -/
theorem Knot.isPi1Injective_boundaryTorus {K : Knot} (hK : ¬ K.1.IsUnknot)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hcore : tubeCore τ = K.1.sphereImage) :
    IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ())) := by
  have hU : ¬ IsUnknotInSphere (tubeCore τ) := fun h => hK <| by
    rw [hcore] at h
    rcases isIsotopic_or_reverse_of_areAmbientIsotopic (K := Knot.unknot) (K' := K)
      (by rw [Knot.sphereImage_unknot]; exact h) with h' | h'
    · exact Link.IsIsotopicUnoriented.symm (Link.IsIsotopic.isIsotopicUnoriented h')
    · exact Link.IsIsotopicUnoriented.symm (Link.IsIsotopicUnoriented.trans
        (Link.isIsotopicUnoriented_reverse Knot.unknot.1) h'.isIsotopicUnoriented)
  have hT := StateSurface.isEmbedding_boundaryTorus hτ
  refine isPi1Injective_range hT fun a l hl => by_contra fun hne => hU ?_
  obtain ⟨γ, hγ⟩ := exists_circle_map_of_loop l
  refine hτ.isUnknotInSphere_of_nullhomotopic Smoothing.handleStraightens (γ := γ) (fun h => ?_)
    ((⟨_, hT.continuous⟩ : C(Torus, knotExterior τ)).comp γ) (fun z => rfl)
    (nullhomotopic_of_circle_loop hl fun t =>
      congrArg (hτ.isTubeFamily.boundaryTorus ()) (hγ t))
  let p : Path (Circle.exp (2 * π * ((0 : I) : ℝ))) (Circle.exp (2 * π * ((0 : I) : ℝ))) :=
    { toFun := fun t => circleParam t
      continuous_toFun := circleParam.continuous
      source' := rfl
      target' := by simp [circleParam, Circle.exp_two_pi] }
  have h0 : a = γ (Circle.exp (2 * π * ((0 : I) : ℝ))) := ((hγ 0).trans l.source).symm
  have hp := (h.path_map_homotopic p (Path.refl _)).pathCast h0 h0
  refine hne ?_
  convert hp using 1
  · exact Path.ext (funext fun t => (hγ t).symm)
  · exact Path.ext (funext fun t => h0)

end Canon

end
