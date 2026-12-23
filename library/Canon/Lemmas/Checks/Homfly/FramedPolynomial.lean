/-
The framed Homfly polynomial by its formula and by the relations that determine it.
-/
import Canon.Homfly.FramedPolynomial
import Canon.Lemmas.FurtherTheory.CrossingCurl.PlaneBasis
import Canon.Lemmas.Homfly.PlaneValue.Map

/-!
# The framed Homfly polynomial of Aiston and Morton

Aiston and Morton define `X` on framed oriented links by `X L = (x v⁻¹) ^ ω P L`, where `ω` is the
writhe and `P` the Homfly polynomial, and note that the crossing relation and the curl relation
determine it, with its values on the empty link and on the unknot. Both agree with the linear form
of `Homfly.IsFramedHomflyPolynomial`.

## Main results

* `Checks.FramedHomfly.apply_ofFramedLink`: the formula.
* `Checks.FramedHomfly.eq_apply_iff`: the relations and the two values determine it.
-/

noncomputable section

namespace Checks.FramedHomfly

open Set Homfly FurtherTheory.CrossingCurl
open scoped Manifold

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
  {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}

/-- The form takes a framed link to the value of the link. -/
theorem apply_mk (hz : IsUnit z) (h : IsFramedHomflyPolynomial x v z X)
    (L : ClosedLink (univ : Set ℂ)) :
    X (ClosedSkein.mk x v z L) = planeInvariant x v hz L := by
  have e := congrArg (planeValue x v hz) (h.2 (ClosedSkein.mk x v z L))
  rwa [map_smul, planeValue_empty, planeValue_mk, smul_eq_mul, mul_one] at e

/-- **The formula for `X`**: on a framed link with a component it is `x v⁻¹` to the power of the
writhe times the Homfly polynomial, which has the value `(v⁻¹ - v) / z` on the unknot. -/
theorem apply_ofFramedLink (hz : IsUnit z) (h : IsFramedHomflyPolynomial x v z X)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) {k : ℕ}
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k.succ) :
    X (ClosedSkein.mk x v z (ofFramedLink K)) =
      (((x * v⁻¹) ^ (ofFramedLink K).1.writhe : Rˣ) : R) *
        (P k K.toLink.toSphere * (((↑v⁻¹ : R) - v) * ((hz.unit⁻¹ : Rˣ) : R))) := by
  have hK : (ofFramedLink K).2.link = K.toLink := Knot.Link.ext fun i s =>
    congrArg (K.toFun i) (mul_div_cancel₀ s Real.two_pi_pos.ne')
  rw [apply_mk hz h, planeInvariant, ← linkValue_eq_mul_homfly v hz hP, hK]
  rfl

/-- **The relations determine `X`.** A function on framed oriented links is the framed Homfly
polynomial exactly when it is an invariant of isotopy, satisfies the crossing relation and the
curl relation in every oriented coordinate cube, and is `1` on the empty link and `(v⁻¹ - v) / z`
on the unknot with framing zero. -/
theorem eq_apply_iff (hz : IsUnit z) (h : IsFramedHomflyPolynomial x v z X)
    (f : ClosedLink (univ : Set ℂ) → R) :
    (∀ L, f L = X (ClosedSkein.mk x v z L)) ↔
      (∀ L L', FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅) L L' → f L = f L') ∧
      (∀ φ (Tp Tm T₀ : ClosedLink (univ : Set ℂ)),
        Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ →
        ShowsPicture φ positiveCrossing Tp → ShowsPicture φ negativeCrossing Tm →
        ShowsPicture φ orientedSmoothing T₀ → AgreeOff φ Tp Tm → AgreeOff φ Tp T₀ →
        (↑x⁻¹ : R) * f Tp - x * f Tm = z * f T₀) ∧
      (∀ φ (T T' : ClosedLink (univ : Set ℂ)),
        Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ →
        ShowsPicture φ (twistedStrand 1) T → ShowsPicture φ (twistedStrand 0) T' →
        AgreeOff φ T T' → f T = x * ↑v⁻¹ * f T') ∧
      f (ClosedLink.empty univ) = 1 ∧ z * f flatCircle = (↑v⁻¹ : R) - v := by
  constructor
  · intro hf
    refine ⟨fun L L' hL => ?_, fun φ Tp Tm T₀ hφ hp hm h₀ hpm hp0 => ?_,
      fun φ T T' hφ hT hT' ha => ?_, ?_, ?_⟩
    · rw [hf, hf, apply_mk hz h, apply_mk hz h, planeInvariant_eq_of_isotopic x v hz hL]
    · rw [hf, hf, hf, apply_mk hz h, apply_mk hz h, apply_mk hz h]
      exact planeInvariant_skein x v hz hφ hp hm h₀ hpm hp0
    · rw [hf, hf, apply_mk hz h, apply_mk hz h]
      exact planeInvariant_twistedStrand x v hz hφ hT hT' ha
    · rw [hf, h.1]
    · have e := congrArg X (CrossingCurlSkein.smul_closedSkein_circle x v z)
      rw [map_smul, map_smul, h.1, smul_eq_mul, smul_eq_mul, mul_one] at e
      rw [hf]
      exact e
  · rintro ⟨hiso, hcross, hcurl, hempty, hcircle⟩
    -- the function as a linear form on the module of the two relations
    let F : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R :=
      Submodule.liftQ _ (Finsupp.linearCombination R (Quot.lift f hiso)) (Submodule.span_le.2 (by
        rintro _ (⟨φ, Tp, Tm, T₀, hφ, hp, hm, h₀, hpm, hp0, rfl⟩ | ⟨φ, T, T', hφ, hT, hT', ha, rfl⟩)
        · have e := hcross φ Tp Tm T₀ hφ.1 hp hm h₀ hpm hp0
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single]
          exact sub_eq_zero.2 e
        · have e := hcurl φ T T' hφ.1 hT hT' ha
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul]
          exact sub_eq_zero.2 e))
    have hF : ∀ L, F (CrossingCurlSkein.mk x v z L) = f L := fun L =>
      (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)
    have hO : f flatCircle = X (ClosedSkein.mk x v z flatCircle) := by
      have e := congrArg X (CrossingCurlSkein.smul_closedSkein_circle x v z)
      rw [map_smul, map_smul, h.1, smul_eq_mul, smul_eq_mul, mul_one] at e
      exact hz.mul_left_cancel (hcircle.trans e.symm)
    -- that module is free on the empty link and the circle
    obtain ⟨e, h1, h2⟩ := exists_planeBasis x v hz
    have key : ∀ a, F a = X (CrossingCurlSkein.toClosedSkein univ x v z a) := fun a => by
      have ha : a = (e a).1 • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) +
          (e a).2 • CrossingCurlSkein.mk x v z flatCircle :=
        e.injective (by rw [map_add, map_smul, map_smul, h1, h2]; simp)
      rw [ha]
      simp only [map_add, map_smul, hF, CrossingCurlSkein.toClosedSkein_mk, h.1, hempty, hO]
    exact fun L => by rw [← hF, key, CrossingCurlSkein.toClosedSkein_mk]

end Checks.FramedHomfly
