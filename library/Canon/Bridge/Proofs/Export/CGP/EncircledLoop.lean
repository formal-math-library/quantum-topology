import Canon.Bridge.Proofs.Export.CGP.UnionPicture
import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle

/-!
# The flat circle framed by its radial normal

The flat circle whose band is upright has the radial vector as normal, so a union of a ribbon
graph of space with that framed circle is a picture of the closed graph with the upright circle,
which is isotopic to the one with the radially framed band.

## Main results

* `Export.EncircledLoop.exists_isPictureOf_circle`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB Real
open scoped Manifold ContDiff

noncomputable section

namespace Export.EncircledLoop

open Canon Canon.CylinderProfile
open Canon.RibbonValue (withLoops withLoops_isIsotopic_of_framings)
open Canon.Skein.Encircled (side side_mul_self)
open Canon.Skein.RibbonLevel (ClosedGraph)
open RibbonSkein.OtherBridge (IsPictureOf frame3)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The loop of the flat circle: tangents up to positive multiples, radial normals up to positive
multiples and multiples of the tangent. -/
def circleStrands (o : Bool) (U : C) :
    Set (Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ φ, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ⟨!₂[cos φ, side o * sin φ, 0], x • (!₂[-sin φ, side o * cos φ, 0] : Space),
      y • (!₂[cos φ, side o * sin φ, 0] : Space) + w • (!₂[-sin φ, side o * cos φ, 0] : Space), U⟩}

/-- The flat circle with constant turn of the band. -/
def turned (c : ℝ) : CylinderProfile := flat (fun _ => c) 0 contDiff_const (by simp)

/-- The band vectors of the flat circle with constant turn. -/
theorem field_turned (o : Bool) (c t : ℝ) : (turned c).field o t =
    -(cos c • !₂[cos (2 * π * t), side o * sin (2 * π * t), 0] + sin c • !₂[0, 0, 1]) := by
  have ea : deriv (turned c).angle t = 2 * π :=
    (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).deriv
  have eh : deriv (turned c).height t = 0 := deriv_const t (0 : ℝ)
  have hn : (turned c).normal o t = !₂[0, 0, 1] := by
    rw [CylinderProfile.normal, CylinderProfile.speed, ea, eh]
    ext i
    fin_cases i <;> simp [Real.sqrt_sq two_pi_pos.le]
    field_simp
  rw [CylinderProfile.field, hn]
  rfl

/-- The turn that makes the band upright. -/
def uprightTurn (o : Bool) : ℝ := π + side o * (π / 2)

/-- The band vectors of the upright circle. -/
theorem field_upright (o : Bool) (t : ℝ) :
    (turned (uprightTurn o)).field o t = side o • (EuclideanSpace.single 2 1 : Space) := by
  have hc : cos (uprightTurn o) = 0 ∧ sin (uprightTurn o) = -side o := by
    cases o <;> simp [uprightTurn, side, add_comm π, Real.cos_add_pi, Real.sin_add_pi]
  rw [field_turned, hc.1, hc.2]
  ext i
  fin_cases i <;> simp

/-- The bands of two constant turns are homotopic framings. -/
theorem areFramingsHomotopic_turned (o : Bool) (a b : ℝ) :
    AreFramingsHomotopic ((turned a).curve o) ((turned a).field o) ((turned b).field o) := by
  refine ⟨fun u t => (turned (a + Real.smoothTransition u * (b - a))).field o t, ?_,
    fun u => (turned (a + Real.smoothTransition u * (b - a))).isFraming_field o, ?_, ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (turned (a + Real.smoothTransition p.1 * (b - a))).field o p.2
    simp only [field_turned]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · funext t
    simp
  · funext t
    simp

/-- The velocity of the flat circle. -/
theorem curveVelocity_turned (o : Bool) (c t : ℝ) :
    (curveVelocity (𝓡 3) ((turned c).curve o) t : Space) =
      (2 * π) • !₂[-sin (2 * π * t), side o * cos (2 * π * t), 0] := by
  show (mfderiv 𝓘(ℝ) (𝓡 3) ((turned c).curve o) t (1 : ℝ) : Space) = _
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ ((turned c).curve o) t 1 = _
  rw [fderiv_apply_one_eq_deriv, turned, deriv_curve_flat]
  ext i
  fin_cases i <;> simp; ring

/-- **The union with the radially framed circle.** A ribbon graph that is a picture of a bundle
over the disc with that circle added is pictured by a closed graph isotopic to the bundle with
the flat circle banded radially. -/
theorem exists_isPictureOf_circle (o : Bool) (U : C) {T : ClosedGraph C}
    {A B : InManifold C o₃} {s : List (TangleEnd C)} (hb : T.1.IsDiscBundle 2 s)
    (hA : IsPictureOf T A) (hcoupons : B.coupons = A.coupons)
    (hstrands : B.strands = A.strands ∪ circleStrands o U) :
    ∃ (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
        T.1.image) (G : ClosedGraph C),
      IsPictureOf G B ∧ G.IsIsotopic (withLoops T _ (fun _ => U) hd) := by
  have hwall : ∀ c, Disjoint ((turned c).toLink o).toFramedLink.image T.1.image := fun c => by
    refine disjoint_left.2 fun x hx hxT => disjoint_left.1 hb.disjoint_twistWall hxT ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    refine ⟨?_, ?_⟩
    · show cos (2 * π * t) ^ 2 + (side o * sin (2 * π * t)) ^ 2 = 1
      linear_combination sin (2 * π * t) ^ 2 * side_mul_self o + cos_sq_add_sin_sq (2 * π * t)
    · show |(0 : ℝ)| ≤ 1
      simp
  refine ⟨hwall π, withLoops T ((turned (uprightTurn o)).toLink o).toFramedLink (fun _ => U)
    (hwall _), ?_, withLoops_isIsotopic_of_framings T ((turned (uprightTurn o)).toLink o)
      (fun _ => (turned π).field o) (fun _ => (turned π).isFraming_field o)
      (fun _ => areFramingsHomotopic_turned o _ π) (fun _ => U) (hwall _) (hwall π)⟩
  refine UnionPicture.isPictureOf_withLoops (hwall _) hA hcoupons hstrands ?_ ?_
  · rintro _ ⟨φ, x, hx, y, hy, w, rfl⟩
    have hφ : 2 * π * (φ / (2 * π)) = φ := by field_simp
    refine ⟨⟨0, Nat.one_pos⟩, φ / (2 * π), x / (2 * π), div_pos hx two_pi_pos, ?_, ?_, rfl, ?_⟩
    · show _ = !₂[cos (2 * π * (φ / (2 * π))), side o * sin (2 * π * (φ / (2 * π))), 0]
      rw [hφ]
    · refine Eq.trans ?_ (congrArg ((x / (2 * π)) • ·) (curveVelocity_turned o _ _)).symm
      rw [hφ]
      exact ((smul_smul (x / (2 * π)) (2 * π) _).trans
        (by rw [div_mul_cancel₀ _ two_pi_pos.ne']; rfl)).symm
    · have ho : (o₃).toFun (!₂[cos φ, side o * sin φ, 0] : Space) = euclideanOrientation 3 :=
        congrArg (fun O : ManifoldOrientation (𝓡 3) Space =>
          O.orient (!₂[cos φ, side o * sin φ, 0] : Space))
          (Manifold.Orientation.toOther_euclidean 3)
      rw [ho]
      refine (isPositiveFrame_euclidean_det _).2 ?_
      have hpos : 0 < (Matrix.of fun i j : Fin 3 =>
          (![x • (!₂[-sin φ, side o * cos φ, 0] : Space),
            side o • (EuclideanSpace.single 2 1 : Space),
            y • (!₂[cos φ, side o * sin φ, 0] : Space) +
              w • (!₂[-sin φ, side o * cos φ, 0] : Space)] j : Space) i).det := by
        rw [Matrix.det_fin_three]
        simp
        have e1 := sin_sq_add_cos_sq φ
        have e2 := side_mul_self o
        refine lt_of_lt_of_eq (mul_pos hx hy) ?_
        linear_combination -(x * y) * e1 - x * y * (sin φ ^ 2 + cos φ ^ 2) * e2
      refine hpos.trans_eq (congrArg Matrix.det ?_)
      ext i j
      fin_cases j
      · rfl
      · exact congrArg (fun v : Space => v i) (field_upright o _).symm
      · rfl
  · intro i t r hr
    refine ⟨(!₂[cos (2 * π * t), side o * sin (2 * π * t), 0] : Space),
      2 * π * t, r * (2 * π), mul_pos hr two_pi_pos, 1, one_pos, 0, ?_⟩
    refine sigma_tangent_ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (congrArg (r • ·) (curveVelocity_turned o _ t)).trans (smul_smul _ _ _)
    · rw [one_smul, zero_smul, add_zero]

end Export.EncircledLoop

end
